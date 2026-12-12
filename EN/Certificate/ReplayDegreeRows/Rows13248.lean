module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13248
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (7102 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (7102 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7103 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7164 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7164 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (8126 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (8126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (8127 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (8127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (15277 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (15277 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 15341, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (15341 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (15341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (15807 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (15807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (15868 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (15868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (15869 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (15869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (16319 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (16319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44415 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (44539 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 48892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (48892 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (48892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (49087 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (49087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (59132 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (59132 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 59326, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (59326 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (59326 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 59327, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (59327 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (59327 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (61245 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (61245 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (61247 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (61247 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (61308 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (61308 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (61309 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (61309 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 61372, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (112118 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (112118 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (112119 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (112119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (114494 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (114494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (114556 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (114556 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (114557 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (114557 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 120569, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (120569 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (120569 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (120639 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (120639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 120700, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (120700 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (120700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (120701 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (120701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (120702 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (120702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (122682 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (122682 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (122683 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (122683 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 122686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (122686 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (122686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (122687 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (122687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 122746, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (122748 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (122748 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (122749 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (122749 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (128831 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (128831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (128956 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (128956 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[168]? = some ⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[169]? = some ⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[170]? = some ⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[171]? = some ⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[172]? = some ⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[175]? = some ⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[176]? = some ⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[177]? = some ⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[178]? = some ⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[179]? = some ⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[2]? = some ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[3]? = some ⟨6, 2015, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[4]? = some ⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[5]? = some ⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 15341, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 48892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 48892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 59326, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 59327, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 61372, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 120569, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[2]? = some ⟨7, 120569, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 120700, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 120700, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[2]? = some ⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[2]? = some ⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[2]? = some ⟨7, 122682, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 122686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 122686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 122686, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[2]? = some ⟨7, 122686, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 122746, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[2]? = some ⟨7, 122746, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[2]? = some ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[2]? = some ⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[1]? = some ⟨7, 128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[1]? = some ⟨7, 128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[2]? = some ⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[1]? = some ⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[1]? = some ⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[1]? = some ⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[2]? = some ⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[1]? = some ⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[2]? = some ⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-251821) 67108864, #[(⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove1), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove2), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove5), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove6), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove7), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove8), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove9), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove10), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove12), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove14), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove17), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove18), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove19), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove20), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove21), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove22), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove25), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove26), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove27), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove29), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-3625307) 67108864, #[(⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove33), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove34), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove4), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove35), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove36), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove7), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove8), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove37), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove38), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove12), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove39), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove40), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove41), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove42), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove19), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove20), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove43), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove44), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove45), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove46), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove27), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove47), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (740985) 67108864, #[(⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove49), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove50), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove5), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove6), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove35), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove36), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove7), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove8), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove51), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove52), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove14), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove39), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove40), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove53), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove54), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove21), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove22), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove43), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove44), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove55), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove56), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove29), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove47), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-635949) 33554432, #[(⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove57), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove58), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove9), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove10), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove37), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove38), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove12), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove51), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove52), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove14), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove39), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove40), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove59), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove60), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove25), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove26), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove45), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove46), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove27), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove55), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove56), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove29), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove47), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (97543) 67108864, #[(⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove61), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove62), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove17), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove18), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove41), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove42), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove19), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove20), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove53), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove54), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove21), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove22), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove43), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove44), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove59), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove60), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove25), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove26), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove45), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove46), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove27), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove55), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove56), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove29), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove47), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (764569) 67108864, #[(⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove63), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove2), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove34), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove4), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove50), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove6), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove36), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove8), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove58), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove10), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove38), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove12), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove52), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove14), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove40), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove62), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove18), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove42), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove20), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove54), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove22), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove44), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove64), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove26), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove46), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove56), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-109757) 4194304, #[(⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove1), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove2), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove3), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove5), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove6), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove7), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove9), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove10), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove11), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove12), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove13), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove14), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove15), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove17), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove18), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove19), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove20), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove21), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove22), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove25), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove26), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove29), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3860251) 67108864, #[(⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove33), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove34), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove3), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove4), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove35), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove7), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove8), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove37), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove38), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove11), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove12), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove39), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove40), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove15), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove41), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove42), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove19), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove20), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove43), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove44), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove45), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove46), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove47), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-310257) 33554432, #[(⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove65), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove49), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove50), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove5), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove6), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove35), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove7), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove8), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove51), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove52), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove13), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove14), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove39), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove40), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove15), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove16), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove53), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove54), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove21), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove22), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove43), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove44), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove55), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove56), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove29), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove47), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-310257) 33554432, #[(⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2184257) 67108864, #[(⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120569, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120700, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove0), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove61), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove62), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove17), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove18), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove41), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove42), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove19), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove20), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove53), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove54), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove21), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove22), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove43), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove44), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove23), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove24), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove59), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove64), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove25), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove26), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove45), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove46), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove28), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove55), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove56), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove29), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove30), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove47), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove48), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-952101) 33554432, #[(⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove66), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove67), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove68), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove69), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove70), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove71), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove72), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove73), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove74), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove75), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove76), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove77), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove78), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove79), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove80), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove81), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove82), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove83), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove84), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove85), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove86), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove87), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove88), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove89), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove90), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove91), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove92), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove93), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove94), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove95), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove96), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove97), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove98)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-418119) 16777216, #[(⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove66), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove99), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove68), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove100), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove70), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove101), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove72), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove102), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove74), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove103), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove76), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove104), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove78), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove105), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove80), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove106), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove82), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove107), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove84), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove108), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove86), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove109), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove88), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove110), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove90), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove111), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove92), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove112), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove94), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove113), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove96), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove114), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove98)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1985433) 67108864, #[(⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2015, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15341, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove66), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove115), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove69), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove100), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove70), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove116), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove73), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove102), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove74), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove117), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove77), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove104), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove78), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove118), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove81), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove106), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove82), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove119), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove85), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove108), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove86), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove120), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove89), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove110), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove90), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove121), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove93), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove112), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove94), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove122), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove97), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove114), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove98)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1324755) 67108864, #[(⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove123), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove124), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove71), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove101), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove72), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove116), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove73), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove102), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove74), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove125), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove79), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove105), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove80), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove118), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove81), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove106), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove82), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove126), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove87), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove109), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove88), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove120), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove89), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove110), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove90), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove127), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove95), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove113), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove96), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove122), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove97), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove114), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13248.maskMove98)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-1324755) 67108864, #[(⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120701, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows13248
