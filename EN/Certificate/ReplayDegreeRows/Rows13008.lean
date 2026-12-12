module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12864
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (7101 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (7101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (8125 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (8125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 15340, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15340, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (15340 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (15340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (16317 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (16317 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (39670 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (39670 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48044 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (48572 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (48572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (48829 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (48829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (59325 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (59325 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (61176 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (61176 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (61245 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (61245 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (114489 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (114489 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (122681 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (122681 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (122683 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (122683 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[13]? = some ⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[14]? = some ⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[15]? = some ⟨6, 2013, 0, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[16]? = some ⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[19]? = some ⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[20]? = some ⟨6, 2013, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[21]? = some ⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[22]? = some ⟨6, 2013, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[23]? = some ⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[26]? = some ⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[27]? = some ⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[28]? = some ⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[29]? = some ⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[30]? = some ⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 15340, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 15340, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15805, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 39670, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 44407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 44923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48044, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 48821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 48821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 48886, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 59325, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 61245, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[6]? = some ⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[7]? = some ⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 122681, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 122681, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 122681, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 122681, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 122683, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[5]? = some ⟨7, 122683, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[6]? = some ⟨7, 122683, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[7]? = some ⟨7, 122683, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (14583) 16777216, #[(⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove246), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove247), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove243), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-280239) 67108864, #[(⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove217), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove229), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (10739) 2097152, #[(⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove233), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove234), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove250), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (10739) 2097152, #[(⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (49897) 67108864, #[(⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove242), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove243), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove250), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove251), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove229), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-64735) 8388608, #[(⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove183), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove184), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-64735) 8388608, #[(⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-184651) 33554432, #[(⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove217), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove229), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-658791) 33554432, #[(⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove234), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove250), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (184381) 67108864, #[(⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39670, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove249), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove247), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove244), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove229), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-222517) 33554432, #[(⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48044, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove242), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove243), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove250), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove244), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove229), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (569917) 67108864, #[(⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove184), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-236335) 67108864, #[(⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove246), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove247), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove243), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1502147) 67108864, #[(⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove217), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove248), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (383677) 67108864, #[(⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove234), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove238), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (8497) 67108864, #[(⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove249), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove247), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove244), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove248), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13008
