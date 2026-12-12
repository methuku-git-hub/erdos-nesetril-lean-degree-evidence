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

namespace EN.Certificate.ReplayDegreeRows.Rows17440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (45054 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (112119 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (112119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 114556, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (114556 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (114556 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 122619, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (122619 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (122619 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 122749, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (122749 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (122749 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (259965 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (259965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 380411, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (380411 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (380411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (384699 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (384699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (384765 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (384765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (452606 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (452606 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 454525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (454525 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (454525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (458685 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (458685 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 7166, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 44030, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 48055, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 48893, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 48893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 61438, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 61438, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 61438, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 61438, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 112119, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 112126, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 114045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 114045, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 114045, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 114491, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 114556, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 120830, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 122619, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 122619, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 122619, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 122749, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 122749, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 122749, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 122749, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 122749, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 122749, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 122749, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 122749, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 128893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 128893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 128958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 128958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 129022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 129022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 380411, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 380411, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 380411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 380411, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 380411, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[7]? = some ⟨7, 380411, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[8]? = some ⟨7, 380411, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[9]? = some ⟨7, 380411, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 380926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 384699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 384699, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 384699, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 384699, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 384765, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 384765, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[6]? = some ⟨7, 384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[7]? = some ⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[8]? = some ⟨7, 384765, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[9]? = some ⟨7, 384765, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 452606, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 454525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 454525, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[6]? = some ⟨7, 454525, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[7]? = some ⟨7, 454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[8]? = some ⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[9]? = some ⟨7, 454525, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 454654, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 454654, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 458685, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 458685, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1055707) 67108864, #[(⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove169), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove170), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove187), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove172), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove174), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove175), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove177), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1055707) 67108864, #[(⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove169), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove170), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove187), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove172), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove174), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove175), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove177), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-257261) 16777216, #[(⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48055, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove169), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove140), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove178), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove183), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove195), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove172), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove179), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove175), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove184), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove180), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-257261) 16777216, #[(⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48055, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove169), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove140), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove178), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove183), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove195), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove172), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove179), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove175), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove184), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove180), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-946661) 67108864, #[(⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove169), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove152), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove183), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove164), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove184), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove182), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove177), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove180), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-946661) 67108864, #[(⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452606, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259965, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove169), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove152), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove183), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove164), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove184), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove182), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove177), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove180), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-598957) 33554432, #[(⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove173), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove161), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1065481) 67108864, #[(⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove124), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove161), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-15931) 1048576, #[(⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove140), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-513903) 33554432, #[(⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove148), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove173), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-34441) 2097152, #[(⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove152), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove161), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-917103) 67108864, #[(⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove154), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove173), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove153), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove161), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove159), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1061) 131072, #[(⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-862885) 33554432, #[(⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove124), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove193), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove160), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove194), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-2063319) 67108864, #[(⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove140), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-157495) 8388608, #[(⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove148), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove158), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove157), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows17440
