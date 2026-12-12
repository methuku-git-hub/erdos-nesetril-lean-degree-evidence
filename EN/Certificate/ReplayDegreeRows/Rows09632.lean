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

namespace EN.Certificate.ReplayDegreeRows.Rows09632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 3071, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3071, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (3071 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (3071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 4095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (4095 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (4095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7927 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7935 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 8191, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (8191 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (8191 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 40695, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (40695 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (40695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (40703 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (40703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (40959 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (40959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (42479 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (42479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 42495, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (42495 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (42495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (43007 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (43007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 45055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (45055 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 49087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (49087 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (49087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 49151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (59325 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (59325 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 59327, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (59327 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (59327 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 61375, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 65471, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (65535 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (65535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[39]? = some ⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[44]? = some ⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[45]? = some ⟨6, 1023, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[46]? = some ⟨6, 1023, 1, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[48]? = some ⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[49]? = some ⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[50]? = some ⟨6, 1023, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[51]? = some ⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[52]? = some ⟨6, 1023, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[53]? = some ⟨6, 1023, 1, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[57]? = some ⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[58]? = some ⟨6, 1023, 1, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[59]? = some ⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 3071, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 3071, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 3071, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 3071, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 4095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7935, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 7935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 7935, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 8191, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 8191, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 40695, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 42495, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 42495, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 42495, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 42495, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 42495, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 43007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 44923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 44923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44927, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 44927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 44927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 44927, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 44927, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[10]? = some ⟨7, 44927, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[11]? = some ⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[12]? = some ⟨7, 44927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[13]? = some ⟨7, 44927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[14]? = some ⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[15]? = some ⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 45055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 45055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 45055, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 45055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 45055, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 49087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 49151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 59325, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 59327, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 59327, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 61373, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 61375, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 61375, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 61375, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 61375, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[7]? = some ⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[8]? = some ⟨7, 61375, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[9]? = some ⟨7, 61375, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[10]? = some ⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[11]? = some ⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[6]? = some ⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 65471, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (439581) 67108864, #[(⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove65), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove34), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove38), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (123561) 33554432, #[(⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove71), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove59), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove72), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove73), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove64), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove74), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove75), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (123561) 33554432, #[(⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove71), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove59), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove72), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove73), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove64), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove74), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove75), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-67789) 67108864, #[(⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove71), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove1), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove76), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove77), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove78), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove79), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-67789) 67108864, #[(⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove71), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove1), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove76), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove77), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove78), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove79), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1875077) 33554432, #[(⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove65), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove34), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove80), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove81), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove73), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove77), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove82), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove83), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove75), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove79), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-1875077) 33554432, #[(⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-617865) 67108864, #[(⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove59), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove64), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove67), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-486399) 67108864, #[(⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove68), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove69), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove52), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove64), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove67), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-148945) 16777216, #[(⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove1), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1352207) 67108864, #[(⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove70), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove69), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove81), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove67), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2828199) 67108864, #[(⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove84), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove81), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1399875) 33554432, #[(⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove50), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove52), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove64), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove67), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove42), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove46), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1090621) 67108864, #[(⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59327, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove59), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove61), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove39), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove51), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove64), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove55), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove67), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove43), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove47), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-638503) 33554432, #[(⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59327, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove68), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove60), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove69), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove62), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove63), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove40), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove66), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove52), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove64), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove56), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove67), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove44), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove45), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove48), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove49), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-163999) 8388608, #[(⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove33), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove1), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove2), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove3), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove5), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove6), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove7), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove8), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove9), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove10), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove11), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove12), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove13), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove14), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove15), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove16), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove17), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove18), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove19), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove20), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove21), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove22), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove23), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove24), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove25), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove26), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove27), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove28), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove29), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove30), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove31), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09632
