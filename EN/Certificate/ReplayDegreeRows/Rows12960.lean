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

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows12960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15804 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15804 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (59324 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (59324 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (61112 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (61112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (61244 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (61244 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (112110 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (112110 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (122682 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (122682 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (128831 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (128831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[11]? = some ⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[12]? = some ⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[13]? = some ⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[14]? = some ⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[15]? = some ⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[18]? = some ⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[19]? = some ⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[22]? = some ⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[23]? = some ⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[24]? = some ⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[25]? = some ⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[26]? = some ⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44405, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44405, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 48828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[11]? = some ⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[12]? = some ⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[13]? = some ⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[14]? = some ⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[15]? = some ⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[16]? = some ⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[17]? = some ⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 61244, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 61244, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 61244, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 61372, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[8]? = some ⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 122682, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 122682, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 122682, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[8]? = some ⟨7, 122682, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[9]? = some ⟨7, 122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (4787743) 33554432, #[(⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove120), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove124), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (8555543) 67108864, #[(⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove154), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove156), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove155), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove157), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-522078633256605556669086143674531717) 6928187166872959493434445777785061376, #[(⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove148), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove149), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove158), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove157), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove151), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-6130643) 67108864, #[(⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove159), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove124), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove149), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove153), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove151), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (17956949) 67108864, #[(⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove152), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove156), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove155), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove158), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove157), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove153), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove151), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-682745) 33554432, #[(⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 44405, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove160), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove161), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove162), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove163), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove164), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-682745) 33554432, #[(⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 44405, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove160), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove161), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove162), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove163), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove164), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (1653534672575780437501117991055) 35494216806390423241907689750528, #[(⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove165), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove166), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove162), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove167), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove168), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove141), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove169), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove170), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove164), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove171), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-682745) 33554432, #[(⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove160), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove161), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove162), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove163), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove164), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-682745) 33554432, #[(⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 8124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove160), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove161), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove162), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove163), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove164), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (1563167) 33554432, #[(⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 16316, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove165), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove166), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove162), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove167), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove168), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove141), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove169), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove170), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove164), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove171), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-7779317) 67108864, #[(⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove172), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove173), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (5473165) 33554432, #[(⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove120), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove174), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove124), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove172), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove175), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove173), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (20758041) 67108864, #[(⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove174), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove176), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove175), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove173), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove157), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-13098145133629380598584135555623) 141976867225561692967630759002112, #[(⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove148), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove149), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove158), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove157), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove151), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-6334205) 33554432, #[(⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove159), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove124), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove149), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove153), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove151), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12960
