module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12096
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows12144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (6845 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (6845 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (6847 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7093 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7093 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7869 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (7870 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (7870 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (7871 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (7871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (15797 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (15797 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (15799 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (15799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (15807 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (15807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (39542 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (39666 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (39666 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (41959 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (41959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (42239 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (43889 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (43889 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44351 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (44403 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (44403 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (44406 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (44406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44470 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44470 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (44476 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44478 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44536 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44862 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44863 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48564 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48565 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48567 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48573 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48575 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48701 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48825 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48826 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 48828, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48829 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (111990 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (111990 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (111991 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (111991 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (111998 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (111998 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (113977 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (113977 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 113978, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (113978 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (113978 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 113982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (114034 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (114034 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114040, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (114040 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (114040 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (114041 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (114041 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 114042, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (114044 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (114044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 120383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (120383 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (120383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (120443 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (120443 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 120444, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (120444 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (120444 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 120445, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (120445 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (120445 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (120569 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (120569 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (120570 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (120570 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (120571 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (120571 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (120574 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (120574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (120639 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (120639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (120700 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (120700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (120701 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (120701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : sharedTargetsOK_seven (120702 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, sharedTargetsOK_seven_sound (120702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def keys97 : List PatternKey := [⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK97 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys97 = true := by
  decide +kernel

def targetPart97 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys97, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK97⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[239]? = some ⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[240]? = some ⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[241]? = some ⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[242]? = some ⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[243]? = some ⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[246]? = some ⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[247]? = some ⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[248]? = some ⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[249]? = some ⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[250]? = some ⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[251]? = some ⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[2]? = some ⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[3]? = some ⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[4]? = some ⟨6, 1887, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[5]? = some ⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[6]? = some ⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 48828, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 111990, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 113978, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[2]? = some ⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[3]? = some ⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 113982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[2]? = some ⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 114040, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 114042, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 120383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 120443, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[1]? = some ⟨7, 120443, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 120444, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[1]? = some ⟨7, 120444, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 120445, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[1]? = some ⟨7, 120445, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[2]? = some ⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[3]? = some ⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[1]? = some ⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[1]? = some ⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[1]? = some ⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[1]? = some ⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[1]? = some ⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[1]? = some ⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[0]? = some ⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[1]? = some ⟨7, 120702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[2]? = some ⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[3]? = some ⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[0]? = some ⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[1]? = some ⟨7, 120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[2]? = some ⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[3]? = some ⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[0]? = some ⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart97.property _
    (List.mem_of_getElem? (show keys97[0]? = some ⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-3508773) 67108864, #[(⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove1), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove2), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove3), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove4), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove5), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove6), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove7), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove8), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove9), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove10), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove11), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove12), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove13), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove14), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove17), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove18), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove19), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove20), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove21), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove22), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove25), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove26), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2620899) 67108864, #[(⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove33), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove34), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove3), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove4), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove36), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove7), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove8), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove37), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove38), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove11), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove12), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove39), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove40), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove41), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove65), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove19), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove20), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove43), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove44), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove64), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-898161) 33554432, #[(⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove49), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove50), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove5), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove6), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove36), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove7), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove8), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove51), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove52), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove13), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove14), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove39), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove40), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove53), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove54), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove21), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove43), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove44), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove55), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove56), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-225671) 4194304, #[(⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove57), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove58), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove9), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove10), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove37), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove38), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove11), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove12), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove51), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove52), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove13), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove14), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove39), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove40), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove68), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove60), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove25), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove26), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove64), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove55), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove56), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-672963) 33554432, #[(⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove61), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove62), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove17), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove18), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove41), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove65), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove19), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove20), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove53), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove54), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove21), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove43), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove44), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove68), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove60), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove25), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove26), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove64), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove55), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove56), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1376111) 67108864, #[(⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove63), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove2), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove34), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove50), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove6), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove36), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove8), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove58), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove10), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove38), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove12), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove52), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove14), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove40), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove62), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove18), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove42), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove20), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove54), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove22), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove44), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove69), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove26), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove46), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove56), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-3207695) 67108864, #[(⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove1), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove2), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove3), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove4), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove73), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove6), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove7), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove8), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove9), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove10), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove11), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove12), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove13), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove14), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove17), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove18), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove19), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove20), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove74), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove22), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove25), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove26), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3231449) 67108864, #[(⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove33), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove34), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove3), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove4), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove35), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove36), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove7), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove8), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove37), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove38), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove11), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove12), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove39), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove41), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove42), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove19), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove20), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove44), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove64), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove46), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2069657) 67108864, #[(⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove49), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove50), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove73), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove6), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove35), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove36), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove7), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove51), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove52), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove13), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove14), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove39), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove53), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove54), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove74), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove22), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove44), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove55), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove56), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-421493) 33554432, #[(⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove57), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove58), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove9), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove10), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove37), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove38), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove11), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove12), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove51), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove52), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove13), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove14), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove39), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove15), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove16), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove68), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove69), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove25), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove26), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove64), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove46), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove55), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove56), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-70073) 4194304, #[(⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove0), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove61), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove62), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove17), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove18), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove41), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove42), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove19), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove20), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove53), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove54), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove74), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove22), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove44), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove24), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove68), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove69), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove25), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove26), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove64), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove46), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove27), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove28), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove55), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove56), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove29), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove30), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove67), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove66), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove31), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-501897) 33554432, #[(⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove76), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove80), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove84), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove85), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove92), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove98), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove100), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove104), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-945747) 67108864, #[(⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove108), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove110), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove112), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove85), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove116), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-70595) 4194304, #[(⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove124), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove125), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove126), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove128), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove98), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-526211) 33554432, #[(⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove132), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove80), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove110), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove125), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove133), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove134), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove98), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove135), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove104), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-521781) 33554432, #[(⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove136), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove84), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove112), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove85), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove126), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove133), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove137), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove100), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove135), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove104), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12144
