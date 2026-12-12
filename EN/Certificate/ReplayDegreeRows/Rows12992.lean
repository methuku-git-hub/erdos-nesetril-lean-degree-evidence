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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows12992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7101 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (8125 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (8125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (15340 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (15340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (15804 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (15804 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (16317 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (16317 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (39670 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (39670 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 44405, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (48044 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (48044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (48572 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (48572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 48828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (48829 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (48829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (59324 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (59324 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (59325 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (59325 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 61112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (61112 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (61112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (61176 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (61176 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 61244, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (61244 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (61244 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (61245 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (61245 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 112110, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (112110 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (112110 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (114489 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (114489 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 114490, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (122681 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (122681 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 122682, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (122682 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (122682 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (122683 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (122683 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 122746, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 128831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (128831 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (128831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[39]? = some ⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[40]? = some ⟨6, 2012, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[41]? = some ⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[1]? = some ⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[2]? = some ⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[3]? = some ⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[4]? = some ⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[6]? = some ⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[7]? = some ⟨6, 2013, 0, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[8]? = some ⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[9]? = some ⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[10]? = some ⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[11]? = some ⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[17]? = some ⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 44405, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 48828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 48829, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 48829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 49084, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 61112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 61244, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 61244, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 61245, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 61245, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 112110, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[5]? = some ⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 114490, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 114554, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[4]? = some ⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 122682, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 122682, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 122682, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[4]? = some ⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[5]? = some ⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 122746, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 122746, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 128831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (1199823) 16777216, #[(⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove154), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove155), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2881525) 16777216, #[(⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove120), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove174), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove124), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (13056123) 67108864, #[(⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61244, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove154), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove174), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove140), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove155), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove157), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-13065) 4194304, #[(⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove183), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove184), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-13065) 4194304, #[(⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-96749) 67108864, #[(⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove217), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove229), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-539677) 67108864, #[(⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove233), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove234), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove238), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-539677) 67108864, #[(⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-24949) 16777216, #[(⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 122747, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove242), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove243), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove238), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove244), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove229), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-411895) 33554432, #[(⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove184), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-162465) 67108864, #[(⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove246), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove247), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove243), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-471703) 67108864, #[(⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove217), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove218), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove248), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-411507) 33554432, #[(⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove234), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove235), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove219), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove220), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove238), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1110831) 67108864, #[(⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove249), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove247), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove221), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove222), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove236), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove237), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove223), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove224), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove244), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove248), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1488045) 67108864, #[(⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove242), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove243), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove225), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove226), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove238), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove239), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove227), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove228), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove244), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove245), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove248), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove230), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove240), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove241), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove231), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove232), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (64869) 67108864, #[(⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove216), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove184), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove185), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove186), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove187), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove188), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove189), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove190), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove191), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove192), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove193), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove194), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove195), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove196), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove197), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove198), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove199), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove200), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove201), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove202), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove203), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove204), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove205), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove206), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove207), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove208), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove209), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove210), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove211), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove212), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove213), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove214), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove215)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12992
