module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12288
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows12320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (6907 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7931, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7931, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7931, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (7931 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (7931 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (15863 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (15863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (44006 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (44006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (44283 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44539 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48631 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48631 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (111981 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (111981 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 111991, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (111991 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (111991 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 112119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (112119 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (112119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (114035 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (114035 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 114039, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 114167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (114167 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (114167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 122616, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (122616 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (122616 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (122617 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (122617 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 122619, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (122619 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (122619 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 122623, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (122623 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (122623 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[11]? = some ⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[12]? = some ⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[13]? = some ⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[18]? = some ⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[19]? = some ⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[20]? = some ⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[21]? = some ⟨6, 1915, 0, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[22]? = some ⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[23]? = some ⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[25]? = some ⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[26]? = some ⟨6, 1915, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[27]? = some ⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[28]? = some ⟨6, 1915, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[29]? = some ⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[30]? = some ⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[37]? = some ⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨7, 6907, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 7931, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 7931, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 7931, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[7]? = some ⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 15863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 44006, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 44283, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[8]? = some ⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[9]? = some ⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 44471, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[12]? = some ⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[13]? = some ⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[14]? = some ⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[15]? = some ⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[16]? = some ⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[17]? = some ⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[18]? = some ⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[19]? = some ⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 44539, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 44539, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 44539, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[11]? = some ⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[12]? = some ⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[13]? = some ⟨7, 44539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[14]? = some ⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[15]? = some ⟨7, 44539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[16]? = some ⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[17]? = some ⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[18]? = some ⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[19]? = some ⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[20]? = some ⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[21]? = some ⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 48627, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[10]? = some ⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48631, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 48631, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 48631, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[11]? = some ⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 111981, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 111981, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 111991, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 111991, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 111991, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 111991, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 111991, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[8]? = some ⟨7, 111991, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[9]? = some ⟨7, 111991, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[10]? = some ⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[11]? = some ⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[12]? = some ⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[13]? = some ⟨7, 111991, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[14]? = some ⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[15]? = some ⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[16]? = some ⟨7, 111991, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[17]? = some ⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[18]? = some ⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[19]? = some ⟨7, 111991, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 112119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[8]? = some ⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[9]? = some ⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[10]? = some ⟨7, 112119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 114035, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 114035, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 114035, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 114035, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 114039, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 114039, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[10]? = some ⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[11]? = some ⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[12]? = some ⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[13]? = some ⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[14]? = some ⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[15]? = some ⟨7, 114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[16]? = some ⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[17]? = some ⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[18]? = some ⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[19]? = some ⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[20]? = some ⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[21]? = some ⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 114167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[8]? = some ⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[9]? = some ⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[10]? = some ⟨7, 114167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[11]? = some ⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 122616, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 122616, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 122616, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 122616, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 122616, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 122616, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target205 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target206 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target207 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 122617, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target208 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target209 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target210 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target211 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target212 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[7]? = some ⟨7, 122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target213 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[8]? = some ⟨7, 122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target214 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[9]? = some ⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target215 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 122619, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target216 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target217 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target218 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target219 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 122619, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target220 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target221 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target222 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 122619, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target223 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[8]? = some ⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target224 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[9]? = some ⟨7, 122619, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target225 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[10]? = some ⟨7, 122619, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target226 : VerifiedReplayKey :=
  ⟨⟨7, 122623, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 122623, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target227 : VerifiedReplayKey :=
  ⟨⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target228 : VerifiedReplayKey :=
  ⟨⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target229 : VerifiedReplayKey :=
  ⟨⟨7, 122623, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 122623, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-254673) 33554432, #[(⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove123), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove78), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove124), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove109), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove110), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove125), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove127), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target222, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target226, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-191183) 33554432, #[(⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove138), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove82), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove137), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove111), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove112), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove125), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove133), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target222, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target226, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-158769) 33554432, #[(⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove131), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove90), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove132), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove115), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove116), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove127), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove133), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target222, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target226, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1455481) 67108864, #[(⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove74), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove75), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove76), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove77), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove78), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove82), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove90), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-953741) 67108864, #[(⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove136), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove75), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove108), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove77), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove124), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove110), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove137), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove132), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove116), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-68647) 4194304, #[(⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6907, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove107), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove76), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove108), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove77), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove109), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove110), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove111), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove115), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove116), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2063207) 67108864, #[(⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove123), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove78), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove124), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove109), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove110), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove125), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove127), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-63445) 8388608, #[(⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove138), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove82), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove137), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove111), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove125), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove133), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-513717) 67108864, #[(⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove131), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove90), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove132), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove115), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove116), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove127), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove133), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-852417) 67108864, #[(⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove74), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove75), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove76), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove77), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove78), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove82), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove90), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-61435) 8388608, #[(⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove136), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove75), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove108), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove77), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove124), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove110), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove137), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove112), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove132), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove116), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-650381) 67108864, #[(⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove107), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove76), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove108), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove77), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove109), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove110), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove111), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove112), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove115), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove116), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-37967) 67108864, #[(⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove139), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove78), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove124), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove109), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove110), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove125), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove140), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-83255) 33554432, #[(⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove138), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove82), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove137), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove111), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove112), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove125), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove126), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove113), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove114), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove133), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (373233) 33554432, #[(⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44006, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122616, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove131), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove90), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove132), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove115), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove116), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove140), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove128), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove117), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove118), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove133), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove134), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove119), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove120), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove129), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove130), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove121), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1915, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-722107) 67108864, #[(⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove106), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove74), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove75), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove76), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove77), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove78), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove79), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove80), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove81), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove82), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove83), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove84), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove85), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove86), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove87), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove88), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove89), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove90), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove91), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove92), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove93), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove94), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove95), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove96), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove97), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove98), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove99), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove100), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove101), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove102), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove103), (target225, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove104), (target229, EN.Certificate.ReplayDegreeMaskMoves.Rows12288.maskMove105)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12320
