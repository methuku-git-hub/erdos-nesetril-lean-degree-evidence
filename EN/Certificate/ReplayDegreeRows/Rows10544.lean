module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10368
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows10544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (6645 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (6645 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (6831 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (6894 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (6894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7863 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (15341 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (15341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (39527 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (39527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39658, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39658, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (39658 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (39658 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (39667 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (39667 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (39674 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (42223 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (42223 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44006 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44025 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44025 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44026 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 44859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 48053, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (48053 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (48053 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (48109 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (48109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48691, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 48694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 48695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 48757, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 48823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 111594, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (111594 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (111594 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (111595 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (111595 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 111981, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (111981 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (111981 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 111983, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (113643 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (113643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 113963, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (113963 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (113963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 113970, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (113970 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (113970 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 113971, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (113971 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (113971 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 114029, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (114029 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (114029 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 114031, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (114031 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (114031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 114034, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (114034 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (114034 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 114035, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (114035 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (114035 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (114036 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (114036 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 114037, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (114037 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (114037 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 114038, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 114039, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 114040, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114040, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114040, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (114040 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (114040 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 114041, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114041, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114041, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (114041 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (114041 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 114042, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (114044 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (114044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[113]? = some ⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[114]? = some ⟨6, 1781, 4, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[115]? = some ⟨6, 1781, 4, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[116]? = some ⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[120]? = some ⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[121]? = some ⟨6, 1781, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[122]? = some ⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[123]? = some ⟨6, 1781, 4, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[124]? = some ⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[125]? = some ⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[127]? = some ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[128]? = some ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[129]? = some ⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[130]? = some ⟨6, 1781, 4, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[131]? = some ⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[132]? = some ⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 39658, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 39658, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 44859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 48053, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48691, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 48694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 48695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 48695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 48757, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 48823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 111594, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 111594, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 111594, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 111981, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 111981, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 111981, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 111983, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 113963, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 113963, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 113970, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 113970, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 113971, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 113971, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 113971, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 114029, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 114029, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 114031, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 114034, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 114034, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 114034, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 114035, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 114036, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 114037, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 114038, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 114039, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 114040, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 114040, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 114040, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 114041, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 114041, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 114041, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 114042, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (215161) 33554432, #[(⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove229), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-446029) 33554432, #[(⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove213), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove229), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-885327) 67108864, #[(⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove213), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1875903) 67108864, #[(⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove229), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1536301) 67108864, #[(⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1738761) 67108864, #[(⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-185149) 16777216, #[(⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-269993) 33554432, #[(⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2245599) 67108864, #[(⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-3073507) 67108864, #[(⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-469277) 16777216, #[(⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-5150959) 67108864, #[(⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-937187) 67108864, #[(⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3385407) 67108864, #[(⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-22087) 2097152, #[(⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove230), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove216), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2887747) 33554432, #[(⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove216), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows10544
