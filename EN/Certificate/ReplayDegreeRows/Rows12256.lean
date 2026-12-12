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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows12256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (6847 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7871 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15799 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (15807 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (15807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (41959 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (41959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (42239 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (44351 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44863 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (48567 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (48567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (48575 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (48575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 48703, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (111991 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (111991 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 113979, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (114034 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (114034 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (120383 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (120383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 120445, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (120445 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (120445 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 120447, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 120569, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (120569 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (120569 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (120574 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (120574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 120575, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120639, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (120639 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (120639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 120702, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (120702 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (120702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[107]? = some ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[114]? = some ⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[115]? = some ⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[116]? = some ⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[117]? = some ⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[118]? = some ⟨6, 1887, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[119]? = some ⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[121]? = some ⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[122]? = some ⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[123]? = some ⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[124]? = some ⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[125]? = some ⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[126]? = some ⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[131]? = some ⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[132]? = some ⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[133]? = some ⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 7157, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 44537, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44863, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 48695, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 48703, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 48703, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 48703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 48703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 48703, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 48827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 48827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 48831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 59071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[6]? = some ⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 111991, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 111991, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 111991, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 111999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[6]? = some ⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 113979, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 113979, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 113979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 113979, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[6]? = some ⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 113983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[6]? = some ⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[6]? = some ⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 120383, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 120383, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 120445, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 120445, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 120445, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 120445, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 120445, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[5]? = some ⟨7, 120445, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[6]? = some ⟨7, 120445, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[7]? = some ⟨7, 120445, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 120447, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 120447, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[6]? = some ⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[7]? = some ⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 120569, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 120569, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 120574, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 120575, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 120639, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 120639, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target205 : VerifiedReplayKey :=
  ⟨⟨7, 120639, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 120639, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target206 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 120702, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target207 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target208 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target209 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target210 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[4]? = some ⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target211 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[5]? = some ⟨7, 120702, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target212 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[6]? = some ⟨7, 120702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target213 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[7]? = some ⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target214 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target215 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target216 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target217 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target218 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target219 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 120703, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target220 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[6]? = some ⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target221 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[7]? = some ⟨7, 120703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target222 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target223 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target224 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target225 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 120830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target226 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target227 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target228 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target229 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-867423) 67108864, #[(⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove138), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove147), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove116), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove128), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove134), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove137), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove146), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove135), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target222, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target226, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1322705) 67108864, #[(⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove76), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove80), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove154), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove147), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove155), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove157), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-338149) 16777216, #[(⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove108), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove110), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove112), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove116), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-819983) 33554432, #[(⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove124), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove125), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove126), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove128), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove155), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-937431) 67108864, #[(⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove153), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove80), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove110), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove125), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove133), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove150), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-141647) 16777216, #[(⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove136), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove154), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove112), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove126), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove133), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove137), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove157), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove150), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2978021) 67108864, #[(⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove138), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove147), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove116), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove128), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove155), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove137), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove157), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove150), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-80259) 16777216, #[(⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove76), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove80), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove154), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove147), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove146), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-69821) 8388608, #[(⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove108), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove110), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove112), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove116), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-892677) 67108864, #[(⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove124), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove125), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove126), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove128), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-616917) 33554432, #[(⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove132), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove80), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove110), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove125), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove133), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove134), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove135), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-206223) 33554432, #[(⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove136), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove154), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove112), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove126), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove133), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove137), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove146), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove135), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-717953) 67108864, #[(⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove138), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove147), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove116), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove128), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove134), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove137), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove146), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove102), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove135), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-896517) 33554432, #[(⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120639, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove76), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove80), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove84), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove88), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove92), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove96), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove143), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove144), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove145), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target229, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-390485) 33554432, #[(⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove108), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove77), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove110), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove81), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove112), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove141), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove114), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove89), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove116), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove93), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove97), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove120), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove101), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove122), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove105), (target225, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target229, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-382635) 16777216, #[(⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove75), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove124), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove78), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove109), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove79), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove125), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove82), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove111), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove83), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove126), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove86), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove113), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove87), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove127), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove90), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove115), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove91), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove128), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove94), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove117), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove95), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove129), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove142), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove119), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove99), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove130), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove144), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove121), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove103), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove131), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove106), (target225, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove123), (target229, EN.Certificate.ReplayDegreeMaskMoves.Rows12096.maskMove107)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12256
