module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09216
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (2942 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (2942 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7805 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7862 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7870 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7870 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (7930 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (7930 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (7932 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (7932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (8126 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (8126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (40698 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (40698 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (42238 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (42486 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (42486 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (42494 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (42494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (44862 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (44924 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (48892 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (48892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (59132 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (59132 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (61116 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (61116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 61180, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 61181, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 61244, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (61244 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (61244 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 61245, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (61245 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (61245 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (61308 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (61308 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (61309 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (61309 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 61372, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 61373, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 61374, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 61375, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[125]? = some ⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[131]? = some ⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[132]? = some ⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[133]? = some ⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[134]? = some ⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[135]? = some ⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[136]? = some ⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[138]? = some ⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[139]? = some ⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[140]? = some ⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[141]? = some ⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[142]? = some ⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[147]? = some ⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[148]? = some ⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[149]? = some ⟨6, 958, 7, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[5]? = some ⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 48892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[5]? = some ⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 61180, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 61181, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 61244, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 61245, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 61372, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 61373, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target205 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 61374, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target206 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target207 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target208 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target209 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 61375, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target210 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target211 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target212 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-120585) 16777216, #[(⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove33), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove34), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove78), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove67), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove69), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove79), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove42), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (576829) 16777216, #[(⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove50), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove35), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove72), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (1451) 33554432, #[(⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove58), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove67), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove68), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (2047567) 67108864, #[(⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove62), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove38), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove63), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-126525) 8388608, #[(⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove1), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove17), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (2263813) 33554432, #[(⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove34), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove35), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove67), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove38), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove42), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-254969) 16777216, #[(⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove64), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove72), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove68), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove63), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove17), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove42), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-5228715) 67108864, #[(⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove50), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove35), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove54), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-350271) 8388608, #[(⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove58), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove67), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove68), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (1062237) 33554432, #[(⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove62), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove38), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove63), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove46), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (738981) 16777216, #[(⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove1), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove17), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2760221) 33554432, #[(⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove33), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove34), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove35), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove67), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove38), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove42), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove46), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-2760221) 33554432, #[(⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2613031) 67108864, #[(⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove50), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove35), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove72), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-136251) 33554432, #[(⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove58), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove67), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove68), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-175207) 8388608, #[(⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove62), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove69), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove70), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09296
