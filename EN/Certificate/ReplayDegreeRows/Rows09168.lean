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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (2941 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (2941 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (2942 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (2942 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (3965 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (3965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (7154 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (7154 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (7805 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (7805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (7862 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (7862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (7867 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (7867 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (7870 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (7870 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (7930 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (7930 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (7932 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (7932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (7933 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (7933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (8126 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (8126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (40565 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (40565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (40573 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (40573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (40698 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (40698 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (40699 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (40699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (42219 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (42219 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (42238 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (42486 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (42486 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (42493 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (42493 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (42494 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (42494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44406 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44541 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (44862 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (44924 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48825 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48827, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48891 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48892 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (59065 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (59065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (59132 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (59132 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 61113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 61115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (61116 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (61116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 61177, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 61179, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (61244 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (61244 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (61245 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (61245 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (61308 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (61308 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (61309 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (61309 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (61311 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (61311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[74]? = some ⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[75]? = some ⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[76]? = some ⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[81]? = some ⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[82]? = some ⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[83]? = some ⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[1]? = some ⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[2]? = some ⟨6, 958, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[3]? = some ⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[4]? = some ⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[5]? = some ⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[11]? = some ⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[4]? = some ⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[5]? = some ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[6]? = some ⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[4]? = some ⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48827, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[4]? = some ⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 61113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 61115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 61117, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 61177, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 61179, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 61181, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 61245, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[2]? = some ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 61309, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[2]? = some ⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[3]? = some ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[4]? = some ⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 61373, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 61375, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-499353) 16777216, #[(⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove157), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove154), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove158), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-3779653) 67108864, #[(⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove144), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove148), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2820931) 67108864, #[(⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove159), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove111), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove155), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove135), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove158), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove148), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (370399) 33554432, #[(⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove94), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove95), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove96), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove111), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (370399) 33554432, #[(⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove94), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove95), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove96), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove111), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-103607) 2097152, #[(⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove94), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove127), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove135), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-103607) 2097152, #[(⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove94), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove127), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove135), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨957, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (1673337) 67108864, #[(⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove143), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove144), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove148), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (1673337) 67108864, #[(⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (256659) 67108864, #[(⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove175), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove176), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove177), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove178), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove179), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove180), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove181), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove182), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove183), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove184), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove185), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove186), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove187), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove188), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove189), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove190), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove191), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove192), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove193), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove194), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove195), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove196), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove197), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove198), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove199), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove200), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove201), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove202), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove203), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove204), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove205), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove206), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove207)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-533577) 33554432, #[(⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove175), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove208), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove177), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove209), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove179), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove210), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove181), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove211), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove183), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove212), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove185), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove213), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove187), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove214), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove189), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove215), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove191), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove216), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove193), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove217), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove195), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove218), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove197), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove219), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove199), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove220), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove201), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove221), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove203), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove222), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove205), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove223), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove207)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-88157) 8388608, #[(⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove175), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove224), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove178), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove209), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove179), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove225), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove182), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove211), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove183), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove226), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove186), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove213), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove187), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove227), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove190), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove215), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove191), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove228), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove194), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove217), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove195), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove229), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove198), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove219), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove199), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove230), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove202), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove221), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove203), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove231), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove206), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove223), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove207)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-815) 67108864, #[(⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove175), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove232), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove180), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove210), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove181), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove225), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove182), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove211), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove183), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove233), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove188), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove214), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove227), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove190), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove215), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove191), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove234), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove196), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove218), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove197), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove229), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove198), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove219), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove199), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove235), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove204), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove222), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove205), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove231), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove206), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove223), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove207)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨958, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-127443) 33554432, #[(⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove236), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove237), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove184), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove212), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove185), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove226), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove186), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove213), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove187), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove233), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove188), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove214), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove227), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove190), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove215), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove191), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove238), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove200), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove220), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove201), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove230), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove202), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove221), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove203), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove235), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove204), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove222), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove205), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove231), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove206), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove223), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove207)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-127443) 33554432, #[(⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨958, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-607449) 33554432, #[(⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove175), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove176), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove177), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove178), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove179), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove180), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove181), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove182), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove183), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove184), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove185), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove186), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove187), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove239), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove189), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove190), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove191), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove192), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove193), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove194), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove195), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove240), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove197), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove198), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove199), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove200), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove201), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove202), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove203), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove204), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove205), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove206), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove207)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09168
