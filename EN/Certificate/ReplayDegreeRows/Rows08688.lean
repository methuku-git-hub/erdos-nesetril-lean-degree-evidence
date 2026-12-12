module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08640
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (2879 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (2879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 3065, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (3065 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (3065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (3903 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (3903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7743 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7743 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7867 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7867 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7871 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (40503 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (40503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (40511 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (40511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (40573 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (40573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (40575 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (40575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (41955 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (41955 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (42111 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (42423 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (42423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (42431 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (42431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44351 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (44475 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (48701 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (48701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (48754 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (48754 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (58943 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (58943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (59005 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (59005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (59007 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (59007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (59326 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (59326 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (59327 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (59327 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (59390 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (59390 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[29]? = some ⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[30]? = some ⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[31]? = some ⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[35]? = some ⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[36]? = some ⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[37]? = some ⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[38]? = some ⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[40]? = some ⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[41]? = some ⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[42]? = some ⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[43]? = some ⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[44]? = some ⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[45]? = some ⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 3065, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 48703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 48703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1567141) 67108864, #[(⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove115), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove132), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove99), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove69), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove116), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove72), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove101), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove117), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove119), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove134), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove107), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove120), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-486477) 67108864, #[(⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove128), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove70), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove100), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove71), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove116), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove72), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove101), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove125), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove78), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove129), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove86), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove108), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove87), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove120), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove127), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-719929) 67108864, #[(⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove123), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove124), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove74), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove102), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove117), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove125), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove78), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove126), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove130), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove110), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove127), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-719929) 67108864, #[(⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-914769) 67108864, #[(⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove66), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove67), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove132), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove69), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove135), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove71), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove72), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove74), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove136), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove82), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove83), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove134), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove137), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove87), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove130), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1431591) 67108864, #[(⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove98), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove67), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove99), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove69), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove100), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove71), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove101), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove102), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove106), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove83), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove107), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove108), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove87), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove110), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-623851) 33554432, #[(⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove114), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove115), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove132), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove99), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove69), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove116), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove72), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove101), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove117), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove119), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove134), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove107), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove120), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-623851) 33554432, #[(⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-51127) 8388608, #[(⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove123), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove124), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove74), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove102), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove117), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove125), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove136), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove126), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove130), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove110), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove127), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-51127) 8388608, #[(⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59134, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-37645) 4194304, #[(⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove66), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove67), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove132), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove69), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove70), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove71), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove72), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove138), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove136), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove139), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove83), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove134), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove86), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove87), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove130), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-230127) 16777216, #[(⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove98), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove67), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove99), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove69), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove100), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove71), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove101), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove102), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove106), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove83), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove107), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove108), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove87), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove110), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-442423) 33554432, #[(⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove115), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove132), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove99), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove69), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove116), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove72), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove101), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove117), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove119), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove134), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove107), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove120), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-454721) 33554432, #[(⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove128), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove70), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove100), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove71), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove116), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove72), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove101), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove73), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove125), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove136), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove129), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove86), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove108), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove87), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove120), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-808511) 67108864, #[(⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove124), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove138), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove102), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove117), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove125), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove136), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove126), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove130), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove110), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1130957) 67108864, #[(⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove65), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove131), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove139), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove106), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove83), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove119), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove134), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove107), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove85), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove129), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove86), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove108), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove87), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove120), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove109), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove89), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove126), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove130), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove110), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08688
