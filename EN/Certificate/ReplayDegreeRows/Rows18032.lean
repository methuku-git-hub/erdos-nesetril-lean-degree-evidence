module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayCompact.Counts7Part130
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17856
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8191, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (15870 : ActiveMask 4) ReplayCompact.Counts6.actions152 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 48127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (48127 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (48127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 49151, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 65535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (65535 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (65535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (112638 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (112638 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (113647 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (113647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 114175, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (114557 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (114557 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (122879 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (122879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (260094 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (260094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375783, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (375783 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (375783 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 376063, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (376063 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (376063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 376303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (376303 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (376303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (376318 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (376318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 384511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (384511 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (384511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (384763 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (384763 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (384959 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (384959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 385023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (385023 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (385023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (393149 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (393149 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 393215, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (393215 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (393215 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (425983 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (425983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 454655, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (454655 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (454655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (458751 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (458751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (522111 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (522111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (522238 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (522238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 522239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 524287, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (524287 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (524287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sevenTargetsWithImagesOK (1015743 : ActiveMask 5) ReplayCompact.Counts7.images1040 keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sevenTargetsWithImagesOK_sound (1015743 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1040 ReplayCompact.Counts7.imagesOK1040 _ keysOK33⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 8191, 4, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 48127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 49151, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 65535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 65535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 114175, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 122879, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 375783, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 376063, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 376063, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 376303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 376303, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 376318, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 380927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 384511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 384511, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 384959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 384959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 385023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 385023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 393149, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 393215, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 454655, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 522111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 522239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 524287, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1479849) 67108864, #[(⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove148), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove149), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove138), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2068479) 67108864, #[(⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375783, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove157), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove158), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove140), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove118), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove159), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove170), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove144), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove186), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove126), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove146), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1903265) 67108864, #[(⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove99), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove100), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove107), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove169), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove185), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove118), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove170), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove186), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove126), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-867511) 67108864, #[(⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove161), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove162), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove100), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove133), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove163), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove169), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove198), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove158), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove118), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove143), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove170), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove145), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove126), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-867511) 67108864, #[(⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-104835) 8388608, #[(⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove148), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove149), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove171), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove143), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-104835) 8388608, #[(⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-315785) 33554432, #[(⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375783, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 13, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove157), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove158), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove140), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove118), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove143), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove159), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove170), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove144), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove186), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove145), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove126), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-822923) 33554432, #[(⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove211), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove99), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove100), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove101), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove102), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove107), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove169), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove185), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove110), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove170), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove186), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove126), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-822923) 33554432, #[(⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def row10 : WeightedRow := ⟨mkRat (-822923) 33554432, #[(⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1113825) 67108864, #[(⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove148), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove149), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove103), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove150), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove164), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove134), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove181), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove187), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove106), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove151), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove182), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove189), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove112), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove171), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove113), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove139), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove114), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-1113825) 67108864, #[(⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 385023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-823185) 33554432, #[(⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375783, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 454655, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522239, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove131), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove157), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove115), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove158), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove116), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove140), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove117), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove141), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove165), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove153), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove119), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove154), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove166), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove142), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove183), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove188), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove122), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove159), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove123), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove160), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove170), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove144), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove186), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove202), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove126), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove155), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove184), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove190), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove128), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove172), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove129), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove147), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove130)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-773879) 67108864, #[(⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove212), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove213), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove214), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove215), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove216), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove217), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove218), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove219), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove220), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove221), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove222), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove223), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove224), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove225), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove226), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove227), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove228), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove229), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove230), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove231), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove232), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove233), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove234), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove235), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove236), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove237), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove238), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove239), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove240), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove241), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove242), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove243), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove244)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-582085) 67108864, #[(⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove212), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove245), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove214), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove246), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove216), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove247), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove218), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove248), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove220), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove249), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove222), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove250), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove224), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove251), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove226), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove252), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove228), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove253), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove230), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove254), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove232), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove255), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove234), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove256), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove236), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove257), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove238), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove258), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove240), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove259), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove242), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove260), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove244)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18032
