module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17856
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (48127 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (48127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (65535 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (65535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (113647 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (113647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 114175, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 122879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (122879 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (122879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 131071, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (375783 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (375783 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 376063, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (376063 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (376063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (376303 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (376303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (376318 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (376318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 380927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 384511, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (384511 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (384511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 384959, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (384959 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (384959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 385023, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (385023 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (385023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (393149 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (393149 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (393215 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (393215 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (425983 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (425983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 454655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (454655 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (454655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 458751, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (458751 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (458751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (522111 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (522111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 522239, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (524287 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (524287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 48127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 49151, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 49151, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 114175, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 114175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 114175, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[8]? = some ⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[9]? = some ⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[10]? = some ⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[11]? = some ⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[12]? = some ⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 122879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 122879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 122879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 122879, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 122879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 122879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 122879, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 122879, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 122879, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[12]? = some ⟨7, 122879, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 131071, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 376063, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 376063, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 376063, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 376303, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 376318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 380927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 380927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 380927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 380927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 384511, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 384511, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 384511, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 384511, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 384511, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 384511, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 384959, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 384959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 384959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 384959, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 384959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 384959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[10]? = some ⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[11]? = some ⟨7, 384959, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[12]? = some ⟨7, 384959, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 385023, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 454655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[9]? = some ⟨7, 454655, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[10]? = some ⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[11]? = some ⟨7, 454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[12]? = some ⟨7, 454655, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 458751, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[6]? = some ⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 522239, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-2566473) 67108864, #[(⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove132), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove133), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove136), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove137), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove171), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove140), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove144), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove145), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-3012281) 67108864, #[(⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove149), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove171), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2231491) 33554432, #[(⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove168), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove107), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove163), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove108), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove136), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove137), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove171), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove159), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove124), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove144), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove145), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-239553) 4194304, #[(⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove157), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove158), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove140), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove159), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove124), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove144), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove145), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-705863) 67108864, #[(⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove191), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove99), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove100), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove107), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove192), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove193), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove194), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove195), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-705863) 67108864, #[(⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove191), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove99), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove100), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove107), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove192), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove193), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove194), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove195), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-584833) 67108864, #[(⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove132), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove196), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove135), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove197), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove198), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove193), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove138), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove199), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove140), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove200), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove143), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove201), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove195), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove203), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-803501) 67108864, #[(⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove191), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove149), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove135), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove204), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove138), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove199), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove143), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove205), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove203), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-803501) 67108864, #[(⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove191), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove149), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove135), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove204), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove138), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove199), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove143), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove205), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove203), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-156969) 16777216, #[(⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove157), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove206), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove140), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove200), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove143), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove207), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove194), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove201), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove195), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove205), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove203), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-78569) 4194304, #[(⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove99), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove100), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove107), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove169), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove208), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove194), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2335411) 67108864, #[(⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove162), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove100), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove133), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove163), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove169), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove198), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove158), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove208), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove194), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1544813) 67108864, #[(⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove132), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove133), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove136), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove198), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove138), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove209), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove201), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-780507) 33554432, #[(⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove149), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove138), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-895255) 33554432, #[(⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove168), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove107), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove163), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove169), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove136), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove109), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove198), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove138), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove207), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove194), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove201), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-213453) 8388608, #[(⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove210), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove158), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove208), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove209), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove207), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove194), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove201), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove125), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove167), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18000
