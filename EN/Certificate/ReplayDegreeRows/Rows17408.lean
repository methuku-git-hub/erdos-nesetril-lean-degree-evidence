module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17280
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows17408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (45054 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 61438, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (112119 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (112119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (114556 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (114556 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 122619, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (122619 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (122619 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 122749, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (122749 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (122749 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (259965 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (259965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (380411 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (380411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 380926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (384699 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (384699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 384765, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (384765 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (384765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (452606 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (452606 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (454525 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (454525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 458685, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (458685 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (458685 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[14]? = some ⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[15]? = some ⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 44030, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 48055, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 48055, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 48893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 48893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 61438, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 61438, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 61438, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 61438, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 111598, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 112126, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 114045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 114045, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 114045, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[11]? = some ⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[12]? = some ⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[13]? = some ⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[14]? = some ⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[15]? = some ⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 114491, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 120830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 120830, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 120830, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 122619, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 122619, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 122619, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 122749, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 122749, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 122749, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 122749, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 122749, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 122749, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 122749, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 122749, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[10]? = some ⟨7, 122749, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[11]? = some ⟨7, 122749, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[12]? = some ⟨7, 122749, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[13]? = some ⟨7, 122749, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[14]? = some ⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 122878, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 128893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 128893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 128893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 128958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 128958, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 128958, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 128958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 129022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 380411, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 380411, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 380411, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 380411, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[7]? = some ⟨7, 380411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[8]? = some ⟨7, 380411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[9]? = some ⟨7, 380411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[10]? = some ⟨7, 380411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[11]? = some ⟨7, 380411, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[12]? = some ⟨7, 380411, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[13]? = some ⟨7, 380411, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[14]? = some ⟨7, 380411, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[15]? = some ⟨7, 380411, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 380926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[6]? = some ⟨7, 380926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[7]? = some ⟨7, 380926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 384699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 384699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 384699, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 384699, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 384699, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 384699, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[7]? = some ⟨7, 384699, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 384765, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 384765, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[6]? = some ⟨7, 384765, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[7]? = some ⟨7, 384765, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[8]? = some ⟨7, 384765, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[9]? = some ⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[10]? = some ⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[11]? = some ⟨7, 384765, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[12]? = some ⟨7, 384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[13]? = some ⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[14]? = some ⟨7, 384765, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[15]? = some ⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 385022, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[6]? = some ⟨7, 385022, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[7]? = some ⟨7, 385022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 454525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 454525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target205 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[6]? = some ⟨7, 454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target206 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[7]? = some ⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target207 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[8]? = some ⟨7, 454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target208 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[9]? = some ⟨7, 454525, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target209 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[10]? = some ⟨7, 454525, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target210 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[11]? = some ⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target211 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[12]? = some ⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target212 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[13]? = some ⟨7, 454525, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target213 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[14]? = some ⟨7, 454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target214 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target215 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target216 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target217 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target218 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target219 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target220 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[6]? = some ⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target221 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[7]? = some ⟨7, 454654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target222 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 458685, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target223 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target224 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target225 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 458685, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target226 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 458685, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target227 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target228 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[6]? = some ⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target229 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[7]? = some ⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target230 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target231 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target232 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target233 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-942087) 67108864, #[(⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111598, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove152), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove167), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove156), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target222, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target226, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target230, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-425847) 67108864, #[(⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove154), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove109), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove156), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target218, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target222, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target226, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target230, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-250779) 33554432, #[(⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove167), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target231, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-103173) 33554432, #[(⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove124), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove134), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove164), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target231, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-243027) 16777216, #[(⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove140), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove167), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target231, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-622847) 67108864, #[(⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48055, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove148), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove134), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target231, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1094973) 67108864, #[(⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove152), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove167), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove165), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove164), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target231, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-232973) 16777216, #[(⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove154), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove134), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove165), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove164), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target220, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target223, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target227, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target231, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1146769) 67108864, #[(⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove167), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove109), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove176), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target232, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1929503) 67108864, #[(⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove124), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove109), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target232, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-905793) 33554432, #[(⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove140), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove167), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove192), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target232, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-94915) 8388608, #[(⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48055, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove148), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove176), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove192), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target232, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-204941) 8388608, #[(⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove152), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove167), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove176), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove192), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target232, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-88481) 4194304, #[(⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove154), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove109), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove168), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove176), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target219, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove192), (target224, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target228, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target232, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-632273) 33554432, #[(⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target225, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target233, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-138123) 8388608, #[(⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove124), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove183), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove134), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove184), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target221, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target229, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target233, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows17408
