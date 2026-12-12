module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09600
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (3071 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (3071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (4095 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (4095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7927 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7935 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (8191 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (8191 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (40695 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (40695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (40703 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (40703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (40959 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (40959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (42479 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (42479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (42495 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (42495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (43007 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (43007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (45055 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (49087 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (49087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (59325 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (59325 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (59327 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (59327 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (65535 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (65535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[55]? = some ⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[56]? = some ⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[61]? = some ⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[62]? = some ⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[63]? = some ⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[64]? = some ⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[65]? = some ⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[67]? = some ⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[68]? = some ⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[69]? = some ⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[70]? = some ⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[75]? = some ⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 40703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 40959, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 42495, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 42495, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 43007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 44927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[10]? = some ⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[11]? = some ⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 49087, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 49087, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[8]? = some ⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[9]? = some ⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 49151, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 59325, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 59327, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 59327, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 61373, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 61375, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[7]? = some ⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[8]? = some ⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 65471, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-507569) 67108864, #[(⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove70), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove69), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove38), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove54), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove67), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (80887) 67108864, #[(⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove65), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove34), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove38), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (80887) 67108864, #[(⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-2068539) 67108864, #[(⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove59), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove37), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove41), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove53), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove57), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-577397) 16777216, #[(⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove68), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove69), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove37), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove41), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove52), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove53), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove57), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1628997) 67108864, #[(⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove1), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-1628997) 67108864, #[(⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-223773) 8388608, #[(⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove34), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove37), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove38), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove41), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1796389) 67108864, #[(⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove50), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove52), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove53), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove54), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove57), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2347585) 67108864, #[(⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove59), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove37), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove41), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove53), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove57), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1568777) 67108864, #[(⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59327, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove68), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove69), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove37), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove41), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove52), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove53), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove57), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1793771) 67108864, #[(⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove0), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove1), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-1793771) 67108864, #[(⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-663985) 67108864, #[(⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove65), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove34), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove37), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove38), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove41), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-663985) 67108864, #[(⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-748931) 67108864, #[(⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8191, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove58), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove59), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove37), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove41), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove53), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove57), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09648
