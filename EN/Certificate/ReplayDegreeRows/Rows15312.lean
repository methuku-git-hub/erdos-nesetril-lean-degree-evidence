module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15168
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows15312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5950, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39550 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 40574, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (42493 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (42493 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (43891 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (43891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48625, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48628 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48628 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 111979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (111979 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (111979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (114168 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (114168 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (114494 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (114494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 375909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (375909 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (375909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (375934 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (375934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (376058 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (376058 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (376062 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (376062 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 378107, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (378107 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (378107 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 378359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (378359 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (378359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (380275 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (380275 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 380279, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (380279 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (380279 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (380407 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (380407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (380796 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (380796 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 380797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (380797 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (380797 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (380863 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (380863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5950, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 40574, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 42493, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48625, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48766, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 111979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 375909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 375934, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 376058, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 378107, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 378107, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 378359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 380279, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 380797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-87881) 33554432, #[(⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove137), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove138), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove82), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove113), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove130), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove139), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove90), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove117), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove132), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove140), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove98), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove121), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove134), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove141), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove106), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove125), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove136), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-195879) 67108864, #[(⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove128), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove129), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove84), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove114), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove130), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove131), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove92), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove118), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove132), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove133), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove134), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove135), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove136), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-195879) 67108864, #[(⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-34115) 8388608, #[(⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove137), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove144), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove96), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove145), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove140), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove98), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove121), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove133), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove134), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove143), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove104), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove124), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove141), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove106), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove125), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove135), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove136), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-114919) 67108864, #[(⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove80), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove82), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove84), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove88), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove90), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove92), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove96), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove98), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove104), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove106), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1182983) 67108864, #[(⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove112), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove113), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove146), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove147), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove117), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove118), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove120), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove121), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove125), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-114919) 67108864, #[(⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove80), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove82), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove84), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove88), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove90), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove92), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove96), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove98), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove104), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove106), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (108791) 33554432, #[(⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove128), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove129), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove84), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove146), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove130), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove131), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove92), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove118), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove132), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove148), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove134), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove135), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove136), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (108791) 33554432, #[(⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1182983) 67108864, #[(⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48830, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove112), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove113), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove146), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove147), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove117), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove118), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove120), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove121), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove125), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-29077) 8388608, #[(⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove80), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove82), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove84), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove88), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove90), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove92), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove96), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove104), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove106), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-467981) 33554432, #[(⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove112), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove113), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove114), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove116), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove117), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove118), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove120), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove121), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove124), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove125), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-29077) 8388608, #[(⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove80), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove82), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove84), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove88), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove90), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove92), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove96), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove104), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove106), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-9671) 2097152, #[(⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove128), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove129), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove84), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove114), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove130), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove86), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove131), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove92), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove118), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove132), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove94), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove133), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove100), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove134), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove102), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove135), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove108), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove136), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove110), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-9671) 2097152, #[(⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-467981) 33554432, #[(⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove79), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove112), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove81), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove113), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove83), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove114), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove85), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove115), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove87), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove116), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove89), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove117), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove91), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove118), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove93), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove119), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove95), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove120), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove97), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove121), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove99), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove122), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove101), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove123), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove103), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove124), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove105), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove125), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove107), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove126), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove109), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove127), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15168.maskMove111)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15312
